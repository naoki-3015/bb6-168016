Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 924). *)
Lemma NUM78X2523 : 81771078 = 2 * 40885537 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
