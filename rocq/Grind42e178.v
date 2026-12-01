Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 259). *)
Lemma NUM74X464 : 50971804 = 50971806 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
