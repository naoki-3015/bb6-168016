Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 763). *)
Lemma NUM78X4464 : 211360296 = S 211360295.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
