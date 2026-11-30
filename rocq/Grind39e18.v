Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 25). *)
Lemma NUM71X158 : 1601251241 = S 1601251240.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
