Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 773). *)
Lemma NUM78X1779 : 190527758 = 190527759 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
