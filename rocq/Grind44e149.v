Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 232). *)
Lemma NUM76X1131 : 173231479 = 173231478 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
