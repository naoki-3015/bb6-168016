Require Import Arith Lia.

(* NUM73X factored numeral identities (chunk 14). *)
Lemma NUM73X13 : 314176153700 = S 314176153699.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
