Require Import Arith Lia.

(* NUM64X factored numeral identities (chunk 40). *)
Lemma NUM64X20 : 64816234 = 2 * 800170 + 63215894.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
