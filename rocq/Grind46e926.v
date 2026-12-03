Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 849). *)
Lemma NUM78X1079 : 115201666 = S 115201665.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
