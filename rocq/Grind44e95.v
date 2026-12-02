Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 184). *)
Lemma NUM76X386 : 402043723 = 2 * 84803869 + 232435985.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
