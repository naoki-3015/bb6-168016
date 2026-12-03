Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 704). *)
Lemma NUM78X3921 : 265897871 = 265897873 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
