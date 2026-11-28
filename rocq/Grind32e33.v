Require Import Arith Lia.

(* NUM64X factored numeral identities (chunk 39). *)
Lemma NUM64X19 : 64816234 = 64816236 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
