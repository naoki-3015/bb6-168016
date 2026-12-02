Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 217). *)
Lemma NUM76X419 : 232435987 = 232435986 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
