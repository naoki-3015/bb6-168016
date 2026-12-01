Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 92). *)
Lemma NUM74X580 : 2126128116 = S 2126128115.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
