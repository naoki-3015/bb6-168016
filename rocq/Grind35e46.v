Require Import Arith Lia.

(* NUM67X factored numeral identities (chunk 50). *)
Lemma NUM67X495 : 299764540 = 2 * 149882268 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67X489 : 15581109 = 2 * 7790553 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
