Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 327). *)
Lemma NUM76X804 : 49603190 = 2 * 24801593 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
