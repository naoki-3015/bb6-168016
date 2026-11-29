Require Import Arith Lia.

(* NUM68X factored numeral identities (chunk 57). *)
Lemma NUM68X378 : 117404354 = S 117404353.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
