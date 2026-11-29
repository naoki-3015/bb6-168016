Require Import Arith Lia.

(* NUM68X factored numeral identities (chunk 54). *)
Lemma NUM68X384 : 117404356 = S 117404355.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
