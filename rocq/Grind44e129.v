Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 214). *)
Lemma NUM76X454 : 256674756 = 256674757 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
