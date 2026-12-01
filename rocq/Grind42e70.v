Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 161). *)
Lemma NUM74X567 : 320447342 = S 320447341.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
