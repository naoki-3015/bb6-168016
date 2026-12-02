Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 147). *)
Lemma NUM76X425 : 896198677 = S 896198676.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
