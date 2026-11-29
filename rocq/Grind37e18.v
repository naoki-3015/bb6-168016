Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 114). *)
Lemma NUM69X602 : 125120448 = 125120450 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
