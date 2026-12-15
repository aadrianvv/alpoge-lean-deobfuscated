# Divisibility counts and smooth radicals in progressions

The two passages form one argument. For a prime (p), at most one divisible term lies in each full index bucket of width (p) when the starting term and step are coprime. This gives the count on a shifted interval. For the radical product, switch the order of multiplication and count actual prime factors. The floor part of each prime's exponent is paid from the factorial; the leftover single copy is paid from the small-prime primorial.

[Project 05 P.M09582, lines 8–96](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M09582.lean#L8-L96) is the original source. The checker compares three exact statements to the Edition and rejects use of the replaced proofs. The original hypotheses are retained; this does not prove a progression endpoint or the later Szpiro conclusion.

```sh
lake env python3 scripts/check_examples.py Notes/ProgressionDivisibility --record
python3 scripts/check.py
```
