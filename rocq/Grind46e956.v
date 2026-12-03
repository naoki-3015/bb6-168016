Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 876). *)
Lemma NUM78X4659 : 103525467 = S 103525466.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
