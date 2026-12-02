Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 213). *)
Lemma NUM76X1018 : 263834769 = 2 * 45301646 + 173231477.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
