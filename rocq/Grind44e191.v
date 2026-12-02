Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 270). *)
Lemma NUM76X513 : 126740802 = 126740804 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
