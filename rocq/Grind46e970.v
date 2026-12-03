Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 889). *)
Lemma NUM78X1198 : 101249072 = 101249074 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
