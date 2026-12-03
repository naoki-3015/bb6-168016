Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 597). *)
Lemma NUM78X4306 : 523282014 = 523282016 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
