Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 178). *)
Lemma NUM76X817 : 513349518 = 2 * 256674757 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
