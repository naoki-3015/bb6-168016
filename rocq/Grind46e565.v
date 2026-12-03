Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 523). *)
Lemma NUM78X787 : 759743204 = S 759743203.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
