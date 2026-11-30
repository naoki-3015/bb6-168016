Require Import Arith Lia.

(* NUM73X factored numeral identities (chunk 11). *)
Lemma NUM73X21 : 314176153701 = S 314176153700.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
