Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 60). *)
Lemma NUM71X93 : 129714785 = 129714787 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
