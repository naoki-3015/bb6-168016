Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 528). *)
Lemma NUM78X9 : 738785131 = S 738785130.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
