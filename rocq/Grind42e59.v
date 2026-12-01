Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 151). *)
Lemma NUM74X319 : 462433966 = 462433968 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
