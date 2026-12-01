Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 175). *)
Lemma NUM74X965 : 243950852 = 2 * 121975424 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
