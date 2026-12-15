from dataclasses import replace
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import verify_entry


class TargetTests(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        replacement = patch.object(verify_entry, "ROOT", self.root)
        replacement.start()
        self.addCleanup(replacement.stop)
        self.target = verify_entry.Target("project-01", "SomeResultB", "Source.part",
                                          "Reading.part", "SomeResult.Second")

    def test_wrong_part(self):
        self.target.path.parent.mkdir(parents=True)
        self.target.path.write_text("Source · project-01 · Statements.SomeResultProvedA · lines 1–4\n")
        with self.assertRaisesRegex(ValueError, "Wrong proof wrapper"):
            self.target.source()

    def test_wrong_statement(self):
        self.target.path.parent.mkdir(parents=True)
        target = verify_entry.Target("project-01", "OtherB", "Source.part", "Reading.part",
                                     "SomeResult.Second")
        target.path.write_text("Source · project-01 · Statements.OtherProvedB · lines 1–4\n")
        with self.assertRaisesRegex(ValueError, "Wrong statement"):
            target.source()

    def test_public_statement_must_be_unchanged(self):
        path = self.root / "SomeResult.lean"
        path.write_text("def Second := True\n")
        hashes = {("project-01", "Statements.SomeResult"): sha256(path.read_bytes()).hexdigest()}
        library = SimpleNamespace(lookup=lambda *_: SimpleNamespace(path=path), hashes=hashes)
        verify_entry.check_statement(self.target, library)
        path.write_text("def Second := False\n")
        with self.assertRaisesRegex(ValueError, "differs from the archive"):
            verify_entry.check_statement(self.target, library)

    def test_record_tracks_entry_review_claim_and_full_build(self):
        text = "Source · project-01 · Statements.SomeResultProvedB · lines 1–4\n"
        self.target.path.parent.mkdir(parents=True)
        self.target.path.write_text(text)
        table = self.root / "data"
        table.mkdir()
        (table / "entry-checks.tsv").write_text("project\tentry\tsha256\treview\n")
        wrapper = "Statements.SomeResultProvedB"
        library = SimpleNamespace(lookup=lambda *_: SimpleNamespace(reading=wrapper))
        builds = {wrapper: "full closure"}
        key = self.target.project, self.target.entry
        note = "The second projection gives this claim."
        digest = verify_entry.fingerprint(self.target, wrapper, text, builds, note)
        verify_entry.save_record(self.target, digest, note)
        targets = {key: self.target}
        with patch.object(verify_entry, "catalog", return_value=targets):
            self.assertEqual(verify_entry.check_records(library, builds), {key: (digest, note)})
            with self.assertRaisesRegex(ValueError, "Missing build record"):
                verify_entry.check_records(library, {})
            with self.assertRaisesRegex(ValueError, "Stale entry check"):
                verify_entry.check_records(library, {wrapper: "changed dependency"})
            self.target.path.write_text(text + "-- changed step\n")
            with self.assertRaisesRegex(ValueError, "Stale entry check"):
                verify_entry.check_records(library, builds)
            self.target.path.write_text(text)
            targets[key] = replace(self.target, claim="SomeResult.Other")
            with self.assertRaisesRegex(ValueError, "Stale entry check"):
                verify_entry.check_records(library, builds)
            targets[key] = self.target
            verify_entry.save_record(self.target, digest, "Changed review.")
            with self.assertRaisesRegex(ValueError, "Stale entry check"):
                verify_entry.check_records(library, builds)

    def test_claim_requires_every_part(self):
        from update_progress import entry_summary
        targets = {1: self.target, 2: replace(self.target, entry="SomeResultA", claim="SomeResult.First")}
        self.assertIn("0 of 1 statements", entry_summary(targets, {2: True}))
        self.assertIn("1 of 1 statements", entry_summary(targets, {1: True, 2: True}))
