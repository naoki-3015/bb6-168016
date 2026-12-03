Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 706). *)
Lemma NUM78X3927 : 265897867 = 265897869 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
