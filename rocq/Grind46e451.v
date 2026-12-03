Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 420). *)
Lemma NUM78X4475 : 1368014613 = S 1368014612.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
