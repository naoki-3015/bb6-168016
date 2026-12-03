Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 782). *)
Lemma NUM78X4468 : 183666158 = 2 * 91833076 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
