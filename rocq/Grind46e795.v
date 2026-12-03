Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 730). *)
Lemma NUM78X3968 : 238836997 = 238836999 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
