Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 173). *)
Lemma NUM72X158 : 229357603 = 229357605 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
