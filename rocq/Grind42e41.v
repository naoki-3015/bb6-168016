Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 135). *)
Lemma NUM74X283 : 601326160 = S 601326159.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
