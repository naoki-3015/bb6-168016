Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 423). *)
Lemma NUM78X4483 : 1368014607 = 1368014609 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
