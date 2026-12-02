Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 324). *)
Lemma NUM76X841 : 49603192 = 2 * 24801593 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
