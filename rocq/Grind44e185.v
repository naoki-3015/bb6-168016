Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 265). *)
Lemma NUM76X475 : 128253890 = 2 * 239530 + 127774830.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
