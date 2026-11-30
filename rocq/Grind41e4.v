Require Import Arith Lia.

(* NUM73X factored numeral identities (chunk 12). *)
Lemma NUM73X9 : 314176153700 = 314176153701 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
