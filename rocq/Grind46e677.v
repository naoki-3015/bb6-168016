Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 624). *)
Lemma NUM78X3698 : 426248378 = S 426248377.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
