Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 793). *)
Lemma NUM78X2667 : 172563566 = S 172563565.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
