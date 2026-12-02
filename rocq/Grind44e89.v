Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 179). *)
Lemma NUM76X819 : 513349518 = S 513349517.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
