Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 247). *)
Lemma NUM74X785 : 61834209 = 2 * 3127509 + 55579191.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
