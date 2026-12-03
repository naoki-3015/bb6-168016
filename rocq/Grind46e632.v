Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 584). *)
Lemma NUM78X3803 : 563772796 = S 563772795.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
