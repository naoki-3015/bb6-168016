Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 329). *)
Lemma NUM76X840 : 49603189 = 2 * 24801593 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
