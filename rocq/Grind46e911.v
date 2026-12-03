Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 835). *)
Lemma NUM78X4166 : 129317144 = S 129317143.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
