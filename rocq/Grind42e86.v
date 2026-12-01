Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 176). *)
Lemma NUM74X967 : 243950852 = S 243950851.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
