Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 621). *)
Lemma NUM78X3704 : 426248380 = S 426248379.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
