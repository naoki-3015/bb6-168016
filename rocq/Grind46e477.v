Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 444). *)
Lemma NUM78X2379 : 1196246506 = 1196246508 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
