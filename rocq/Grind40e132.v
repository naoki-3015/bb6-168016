Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 217). *)
Lemma NUM72X677 : 78435246 = 2 * 39217621 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
