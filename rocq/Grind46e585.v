Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 541). *)
Lemma NUM78X3521 : 717730265 = 717730267 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
