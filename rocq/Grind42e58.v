Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 150). *)
Lemma NUM74X318 : 462433968 = 462433970 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
