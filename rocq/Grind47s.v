Require Import Arith Lia.

(* Factored closed identities for the big pop12       *)
(* singletons of CASCADE79 (the S60r pattern).        *)
Lemma S79rb1 : 11542991639998 = 1436775402621 + 10106216237377.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma S79rb2 : 22446208632779 = 2233776158025 + 2 * 10106216237377.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma S79rb3 : 2 <= 2233776158025.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma S79rd1 : 110523173716183 = 32839193990459 + 77683979725724.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma S79rd2 : 155367959451451 = 3 + 2 * 77683979725724.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma S79rd3 : 2 <= 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
