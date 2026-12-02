Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 220). *)
Lemma NUM76X414 : 232435981 = 232435983 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
