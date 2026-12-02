Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 198). *)
Lemma NUM76X1141 : 304025062 = 2 * 152012527 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
