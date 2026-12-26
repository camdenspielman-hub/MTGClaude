import MTG.Rules

/-!
Generated from rule 205.3 by `scripts/gen_subtypes.py`. Do not edit by hand.
-/

namespace MTG

/-- Rule 205.3g. -/
@[cr "205.3g"]
inductive ArtifactType where
  | «attraction» | «blood» | «bobblehead» | «book» | «clue» | «communicator» | «contraption»
  | «equipment» | «food» | «fortification» | «gold» | «heartwood» | «incubator» | «infinity»
  | «junk» | «lander» | «map» | «mutagen» | «powerstone» | «spacecraft» | «stone» | «treasure»
  | «vehicle» | «vibranium»
  deriving DecidableEq, Repr, Inhabited, Ord, Lean.ToExpr

/-- Every ArtifactType with its printed name. -/
def ArtifactType.table : List (String × ArtifactType) := [
  ("Attraction", .«attraction»), ("Blood", .«blood»), ("Bobblehead", .«bobblehead»),
  ("Book", .«book»), ("Clue", .«clue»), ("Communicator", .«communicator»),
  ("Contraption", .«contraption»), ("Equipment", .«equipment»), ("Food", .«food»),
  ("Fortification", .«fortification»), ("Gold", .«gold»), ("Heartwood", .«heartwood»),
  ("Incubator", .«incubator»), ("Infinity", .«infinity»), ("Junk", .«junk»),
  ("Lander", .«lander»), ("Map", .«map»), ("Mutagen", .«mutagen»), ("Powerstone", .«powerstone»),
  ("Spacecraft", .«spacecraft»), ("Stone", .«stone»), ("Treasure", .«treasure»),
  ("Vehicle", .«vehicle»), ("Vibranium", .«vibranium»)]

/-- Rule 205.3h. -/
@[cr "205.3h"]
inductive EnchantmentType where
  | «aura» | «background» | «cartouche» | «case» | «class» | «curse» | «plan» | «role» | «room»
  | «rune» | «saga» | «shard» | «shrine»
  deriving DecidableEq, Repr, Inhabited, Ord, Lean.ToExpr

/-- Every EnchantmentType with its printed name. -/
def EnchantmentType.table : List (String × EnchantmentType) := [
  ("Aura", .«aura»), ("Background", .«background»), ("Cartouche", .«cartouche»),
  ("Case", .«case»), ("Class", .«class»), ("Curse", .«curse»), ("Plan", .«plan»),
  ("Role", .«role»), ("Room", .«room»), ("Rune", .«rune»), ("Saga", .«saga»),
  ("Shard", .«shard»), ("Shrine", .«shrine»)]

/-- Rule 205.3i. -/
@[cr "205.3i"]
inductive LandType where
  | «cave» | «desert» | «forest» | «gate» | «island» | «lair» | «locus» | «mine» | «mountain»
  | «plains» | «planet» | «powerPlant» | «sphere» | «swamp» | «tower» | «town» | «urzas»
  deriving DecidableEq, Repr, Inhabited, Ord, Lean.ToExpr

/-- Every LandType with its printed name. -/
def LandType.table : List (String × LandType) := [
  ("Cave", .«cave»), ("Desert", .«desert»), ("Forest", .«forest»), ("Gate", .«gate»),
  ("Island", .«island»), ("Lair", .«lair»), ("Locus", .«locus»), ("Mine", .«mine»),
  ("Mountain", .«mountain»), ("Plains", .«plains»), ("Planet", .«planet»),
  ("Power-Plant", .«powerPlant»), ("Sphere", .«sphere»), ("Swamp", .«swamp»),
  ("Tower", .«tower»), ("Town", .«town»), ("Urza's", .«urzas»)]

/-- Rule 205.3j. -/
@[cr "205.3j"]
inductive PlaneswalkerType where
  | «ajani» | «aminatou» | «angrath» | «arlinn» | «arzakon» | «ashiok» | «bahamut» | «basri»
  | «bolas» | «calix» | «chandra» | «comet» | «dack» | «dakkon» | «daretti» | «davriel»
  | «dellian» | «dihada» | «domri» | «dovin» | «dyfed» | «ellywick» | «elminster» | «elspeth»
  | «estrid» | «feroz» | «freyalise» | «garruk» | «gideon» | «greensleeves» | «grist» | «guff»
  | «huatli» | «jace» | «jared» | «jaya» | «jeska» | «kaito» | «karn» | «kasmina» | «kaya»
  | «kiora» | «koth» | «liliana» | «lolth» | «lukka» | «minsc» | «mordenkainen» | «nahiri»
  | «narset» | «niko» | «nissa» | «nixilis» | «oko» | «quintorius» | «ral» | «rowan» | «saheeli»
  | «samut» | «sarkhan» | «serra» | «sifa» | «sivitri» | «sorin» | «szat» | «tamiyo» | «tasha»
  | «teferi» | «teyo» | «tezzeret» | «thomil» | «tibalt» | «tyvar» | «ugin» | «urza» | «venser»
  | «vivien» | «vraska» | «vronos» | «will» | «windgrace» | «worzel» | «wrenn» | «xenagos»
  | «yanggu» | «yanling» | «zariel»
  deriving DecidableEq, Repr, Inhabited, Ord, Lean.ToExpr

/-- Every PlaneswalkerType with its printed name. -/
def PlaneswalkerType.table : List (String × PlaneswalkerType) := [
  ("Ajani", .«ajani»), ("Aminatou", .«aminatou»), ("Angrath", .«angrath»), ("Arlinn", .«arlinn»),
  ("Arzakon", .«arzakon»), ("Ashiok", .«ashiok»), ("Bahamut", .«bahamut»), ("Basri", .«basri»),
  ("Bolas", .«bolas»), ("Calix", .«calix»), ("Chandra", .«chandra»), ("Comet", .«comet»),
  ("Dack", .«dack»), ("Dakkon", .«dakkon»), ("Daretti", .«daretti»), ("Davriel", .«davriel»),
  ("Dellian", .«dellian»), ("Dihada", .«dihada»), ("Domri", .«domri»), ("Dovin", .«dovin»),
  ("Dyfed", .«dyfed»), ("Ellywick", .«ellywick»), ("Elminster", .«elminster»),
  ("Elspeth", .«elspeth»), ("Estrid", .«estrid»), ("Feroz", .«feroz»),
  ("Freyalise", .«freyalise»), ("Garruk", .«garruk»), ("Gideon", .«gideon»),
  ("Greensleeves", .«greensleeves»), ("Grist", .«grist»), ("Guff", .«guff»),
  ("Huatli", .«huatli»), ("Jace", .«jace»), ("Jared", .«jared»), ("Jaya", .«jaya»),
  ("Jeska", .«jeska»), ("Kaito", .«kaito»), ("Karn", .«karn»), ("Kasmina", .«kasmina»),
  ("Kaya", .«kaya»), ("Kiora", .«kiora»), ("Koth", .«koth»), ("Liliana", .«liliana»),
  ("Lolth", .«lolth»), ("Lukka", .«lukka»), ("Minsc", .«minsc»),
  ("Mordenkainen", .«mordenkainen»), ("Nahiri", .«nahiri»), ("Narset", .«narset»),
  ("Niko", .«niko»), ("Nissa", .«nissa»), ("Nixilis", .«nixilis»), ("Oko", .«oko»),
  ("Quintorius", .«quintorius»), ("Ral", .«ral»), ("Rowan", .«rowan»), ("Saheeli", .«saheeli»),
  ("Samut", .«samut»), ("Sarkhan", .«sarkhan»), ("Serra", .«serra»), ("Sifa", .«sifa»),
  ("Sivitri", .«sivitri»), ("Sorin", .«sorin»), ("Szat", .«szat»), ("Tamiyo", .«tamiyo»),
  ("Tasha", .«tasha»), ("Teferi", .«teferi»), ("Teyo", .«teyo»), ("Tezzeret", .«tezzeret»),
  ("Thomil", .«thomil»), ("Tibalt", .«tibalt»), ("Tyvar", .«tyvar»), ("Ugin", .«ugin»),
  ("Urza", .«urza»), ("Venser", .«venser»), ("Vivien", .«vivien»), ("Vraska", .«vraska»),
  ("Vronos", .«vronos»), ("Will", .«will»), ("Windgrace", .«windgrace»), ("Worzel", .«worzel»),
  ("Wrenn", .«wrenn»), ("Xenagos", .«xenagos»), ("Yanggu", .«yanggu»), ("Yanling", .«yanling»),
  ("Zariel", .«zariel»)]

/-- Rule 205.3k. -/
@[cr "205.3k"]
inductive SpellType where
  | «adventure» | «arcane» | «lesson» | «omen» | «trap»
  deriving DecidableEq, Repr, Inhabited, Ord, Lean.ToExpr

/-- Every SpellType with its printed name. -/
def SpellType.table : List (String × SpellType) := [
  ("Adventure", .«adventure»), ("Arcane", .«arcane»), ("Lesson", .«lesson»), ("Omen", .«omen»),
  ("Trap", .«trap»)]

/-- Rule 205.3m. -/
@[cr "205.3m"]
inductive CreatureType where
  | «advisor» | «aenar» | «aetherborn» | «alien» | «ally» | «andorian» | «android» | «angel»
  | «antelope» | «ape» | «archer» | «archon» | «armadillo» | «army» | «artificer» | «assassin»
  | «assemblyWorker» | «astartes» | «atog» | «aurochs» | «avatar» | «azra» | «badger» | «bajoran»
  | «balloon» | «barbarian» | «bard» | «basilisk» | «bat» | «bear» | «beast» | «beaver»
  | «beeble» | «beholder» | «berserker» | «betazoid» | «bird» | «bison» | «blinkmoth» | «boar»
  | «bolian» | «borg» | «brikar» | «bringer» | «brushwagg» | «caitian» | «camarid» | «camel»
  | «capybara» | «cardassian» | «caribou» | «carrier» | «cat» | «centaur» | «child» | «chimera»
  | «citizen» | «cleric» | «clown» | «cockatrice» | «construct» | «coward» | «coyote» | «crab»
  | «crocodile» | «custodes» | «cyberman» | «cyclops» | «ctan» | «dalek» | «dauthi» | «demigod»
  | «demon» | «denobulan» | «deserter» | «detective» | «devil» | «dinosaur» | «djinn» | «doctor»
  | «dog» | «dragon» | «drake» | «dreadnought» | «drix» | «drone» | «druid» | «dryad» | «dwarf»
  | «echidna» | «edosian» | «efreet» | «egg» | «elAurian» | «elder» | «eldrazi» | «elemental»
  | «elephant» | «elf» | «elk» | «employee» | «eternal» | «excalbian» | «eye» | «faerie»
  | «ferengi» | «ferret» | «fish» | «flagbearer» | «fox» | «fractal» | «frog» | «fungus»
  | «gamer» | «gamma» | «gargoyle» | «germ» | «giant» | «giraffe» | «gith» | «glimmer» | «gnoll»
  | «gnome» | «goat» | «goblin» | «god» | «golem» | «gorgon» | «gorn» | «graveborn» | «gremlin»
  | «griffin» | «guest» | «hag» | «halfling» | «hamster» | «harpy» | «hedgehog» | «hellion»
  | «hero» | «hippo» | «hippogriff» | «hirogen» | «homarid» | «homunculus» | «horror» | «horse»
  | «human» | «hydra» | «hyena» | «illusion» | «illyrian» | «imp» | «incarnation» | «inhuman»
  | «inkling» | «inquisitor» | «insect» | «jackal» | «jellyfish» | «jemHadar» | «juggernaut»
  | «kangaroo» | «kavu» | «kelpien» | «kirin» | «kithkin» | «klingon» | «knight» | «kobold»
  | «kor» | «kraken» | «kree» | «kwejian» | «lamia» | «lammasu» | «lanthanite» | «leech»
  | «lemur» | «leviathan» | «lhurgoyf» | «licid» | «lizard» | «llama» | «lobster» | «manticore»
  | «masticore» | «medusan» | «melkotian» | «mercenary» | «merfolk» | «metathran» | «minion»
  | «minotaur» | «mite» | «mole» | «monger» | «mongoose» | «monk» | «monkey» | «moogle»
  | «moonfolk» | «mount» | «mouse» | «mutant» | «myr» | «mystic» | «nautilus» | «nakuhl»
  | «necron» | «nephilim» | «nightmare» | «nightstalker» | «ninja» | «noble» | «noggle» | «nomad»
  | «nymph» | «ocampa» | «octopus» | «officer» | «ogre» | «ooze» | «orb» | «orc» | «orgg»
  | «orion» | «otter» | «ouphe» | «ox» | «oyster» | «pangolin» | «peasant» | «pegasus»
  | «pentavite» | «performer» | «pest» | «phelddagrif» | «phoenix» | «phyrexian» | «pilot»
  | «pincher» | «pirate» | «plant» | «platypus» | «porcupine» | «possum» | «praetor» | «primarch»
  | «prism» | «processor» | «q» | «qu» | «rabbit» | «raccoon» | «ranger» | «rat» | «rebel»
  | «reflection» | «rhino» | «rigger» | «robot» | «rogue» | «romulan» | «sable» | «salamander»
  | «samurai» | «sand» | «saproling» | «satyr» | «scarecrow» | «scientist» | «scion» | «scorpion»
  | «scout» | «sculpture» | «seal» | «serf» | «serpent» | «servo» | «shade» | «shaman»
  | «shapeshifter» | «shark» | «sheep» | «shiar» | «siren» | «skeleton» | «skrull» | «skunk»
  | «slith» | «sliver» | «sloth» | «slug» | «snail» | «snake» | «soldier» | «soltari»
  | «sorcerer» | «spawn» | «specter» | «spellshaper» | «sphinx» | «spider» | «spike» | «spirit»
  | «splinter» | «sponge» | «spy» | «squid» | «squirrel» | «starfish» | «surrakar» | «survivor»
  | «symbiote» | «synth» | «talaxian» | «talosian» | «tamarian» | «tellarite» | «tentacle»
  | «tetravite» | «thalakos» | «tholian» | «thopter» | «thrull» | «tiefling» | «timeLord»
  | «tosk» | «toy» | «treefolk» | «tribble» | «trill» | «trilobite» | «triskelavite» | «troll»
  | «turtle» | «tyranid» | «unicorn» | «utrom» | «vampire» | «varmint» | «vauNAkat» | «vedalken»
  | «villain» | «volver» | «vorta» | «vulcan» | «wall» | «walrus» | «warlock» | «warrior»
  | «weasel» | «weird» | «werewolf» | «whale» | «wizard» | «wolf» | «wolverine» | «wombat»
  | «worm» | «wraith» | «wurm» | «xindi» | «yeti» | «zombie» | «zubera»
  deriving DecidableEq, Repr, Inhabited, Ord, Lean.ToExpr

/-- Every CreatureType with its printed name. -/
def CreatureType.table : List (String × CreatureType) := [
  ("Advisor", .«advisor»), ("Aenar", .«aenar»), ("Aetherborn", .«aetherborn»),
  ("Alien", .«alien»), ("Ally", .«ally»), ("Andorian", .«andorian»), ("Android", .«android»),
  ("Angel", .«angel»), ("Antelope", .«antelope»), ("Ape", .«ape»), ("Archer", .«archer»),
  ("Archon", .«archon»), ("Armadillo", .«armadillo»), ("Army", .«army»),
  ("Artificer", .«artificer»), ("Assassin", .«assassin»), ("Assembly-Worker", .«assemblyWorker»),
  ("Astartes", .«astartes»), ("Atog", .«atog»), ("Aurochs", .«aurochs»), ("Avatar", .«avatar»),
  ("Azra", .«azra»), ("Badger", .«badger»), ("Bajoran", .«bajoran»), ("Balloon", .«balloon»),
  ("Barbarian", .«barbarian»), ("Bard", .«bard»), ("Basilisk", .«basilisk»), ("Bat", .«bat»),
  ("Bear", .«bear»), ("Beast", .«beast»), ("Beaver", .«beaver»), ("Beeble", .«beeble»),
  ("Beholder", .«beholder»), ("Berserker", .«berserker»), ("Betazoid", .«betazoid»),
  ("Bird", .«bird»), ("Bison", .«bison»), ("Blinkmoth", .«blinkmoth»), ("Boar", .«boar»),
  ("Bolian", .«bolian»), ("Borg", .«borg»), ("Brikar", .«brikar»), ("Bringer", .«bringer»),
  ("Brushwagg", .«brushwagg»), ("Caitian", .«caitian»), ("Camarid", .«camarid»),
  ("Camel", .«camel»), ("Capybara", .«capybara»), ("Cardassian", .«cardassian»),
  ("Caribou", .«caribou»), ("Carrier", .«carrier»), ("Cat", .«cat»), ("Centaur", .«centaur»),
  ("Child", .«child»), ("Chimera", .«chimera»), ("Citizen", .«citizen»), ("Cleric", .«cleric»),
  ("Clown", .«clown»), ("Cockatrice", .«cockatrice»), ("Construct", .«construct»),
  ("Coward", .«coward»), ("Coyote", .«coyote»), ("Crab", .«crab»), ("Crocodile", .«crocodile»),
  ("Custodes", .«custodes»), ("Cyberman", .«cyberman»), ("Cyclops", .«cyclops»),
  ("C'tan", .«ctan»), ("Dalek", .«dalek»), ("Dauthi", .«dauthi»), ("Demigod", .«demigod»),
  ("Demon", .«demon»), ("Denobulan", .«denobulan»), ("Deserter", .«deserter»),
  ("Detective", .«detective»), ("Devil", .«devil»), ("Dinosaur", .«dinosaur»),
  ("Djinn", .«djinn»), ("Doctor", .«doctor»), ("Dog", .«dog»), ("Dragon", .«dragon»),
  ("Drake", .«drake»), ("Dreadnought", .«dreadnought»), ("Drix", .«drix»), ("Drone", .«drone»),
  ("Druid", .«druid»), ("Dryad", .«dryad»), ("Dwarf", .«dwarf»), ("Echidna", .«echidna»),
  ("Edosian", .«edosian»), ("Efreet", .«efreet»), ("Egg", .«egg»), ("El-Aurian", .«elAurian»),
  ("Elder", .«elder»), ("Eldrazi", .«eldrazi»), ("Elemental", .«elemental»),
  ("Elephant", .«elephant»), ("Elf", .«elf»), ("Elk", .«elk»), ("Employee", .«employee»),
  ("Eternal", .«eternal»), ("Excalbian", .«excalbian»), ("Eye", .«eye»), ("Faerie", .«faerie»),
  ("Ferengi", .«ferengi»), ("Ferret", .«ferret»), ("Fish", .«fish»),
  ("Flagbearer", .«flagbearer»), ("Fox", .«fox»), ("Fractal", .«fractal»), ("Frog", .«frog»),
  ("Fungus", .«fungus»), ("Gamer", .«gamer»), ("Gamma", .«gamma»), ("Gargoyle", .«gargoyle»),
  ("Germ", .«germ»), ("Giant", .«giant»), ("Giraffe", .«giraffe»), ("Gith", .«gith»),
  ("Glimmer", .«glimmer»), ("Gnoll", .«gnoll»), ("Gnome", .«gnome»), ("Goat", .«goat»),
  ("Goblin", .«goblin»), ("God", .«god»), ("Golem", .«golem»), ("Gorgon", .«gorgon»),
  ("Gorn", .«gorn»), ("Graveborn", .«graveborn»), ("Gremlin", .«gremlin»),
  ("Griffin", .«griffin»), ("Guest", .«guest»), ("Hag", .«hag»), ("Halfling", .«halfling»),
  ("Hamster", .«hamster»), ("Harpy", .«harpy»), ("Hedgehog", .«hedgehog»),
  ("Hellion", .«hellion»), ("Hero", .«hero»), ("Hippo", .«hippo»), ("Hippogriff", .«hippogriff»),
  ("Hirogen", .«hirogen»), ("Homarid", .«homarid»), ("Homunculus", .«homunculus»),
  ("Horror", .«horror»), ("Horse", .«horse»), ("Human", .«human»), ("Hydra", .«hydra»),
  ("Hyena", .«hyena»), ("Illusion", .«illusion»), ("Illyrian", .«illyrian»), ("Imp", .«imp»),
  ("Incarnation", .«incarnation»), ("Inhuman", .«inhuman»), ("Inkling", .«inkling»),
  ("Inquisitor", .«inquisitor»), ("Insect", .«insect»), ("Jackal", .«jackal»),
  ("Jellyfish", .«jellyfish»), ("Jem'Hadar", .«jemHadar»), ("Juggernaut", .«juggernaut»),
  ("Kangaroo", .«kangaroo»), ("Kavu", .«kavu»), ("Kelpien", .«kelpien»), ("Kirin", .«kirin»),
  ("Kithkin", .«kithkin»), ("Klingon", .«klingon»), ("Knight", .«knight»), ("Kobold", .«kobold»),
  ("Kor", .«kor»), ("Kraken", .«kraken»), ("Kree", .«kree»), ("Kwejian", .«kwejian»),
  ("Lamia", .«lamia»), ("Lammasu", .«lammasu»), ("Lanthanite", .«lanthanite»),
  ("Leech", .«leech»), ("Lemur", .«lemur»), ("Leviathan", .«leviathan»),
  ("Lhurgoyf", .«lhurgoyf»), ("Licid", .«licid»), ("Lizard", .«lizard»), ("Llama", .«llama»),
  ("Lobster", .«lobster»), ("Manticore", .«manticore»), ("Masticore", .«masticore»),
  ("Medusan", .«medusan»), ("Melkotian", .«melkotian»), ("Mercenary", .«mercenary»),
  ("Merfolk", .«merfolk»), ("Metathran", .«metathran»), ("Minion", .«minion»),
  ("Minotaur", .«minotaur»), ("Mite", .«mite»), ("Mole", .«mole»), ("Monger", .«monger»),
  ("Mongoose", .«mongoose»), ("Monk", .«monk»), ("Monkey", .«monkey»), ("Moogle", .«moogle»),
  ("Moonfolk", .«moonfolk»), ("Mount", .«mount»), ("Mouse", .«mouse»), ("Mutant", .«mutant»),
  ("Myr", .«myr»), ("Mystic", .«mystic»), ("Nautilus", .«nautilus»), ("Na'kuhl", .«nakuhl»),
  ("Necron", .«necron»), ("Nephilim", .«nephilim»), ("Nightmare", .«nightmare»),
  ("Nightstalker", .«nightstalker»), ("Ninja", .«ninja»), ("Noble", .«noble»),
  ("Noggle", .«noggle»), ("Nomad", .«nomad»), ("Nymph", .«nymph»), ("Ocampa", .«ocampa»),
  ("Octopus", .«octopus»), ("Officer", .«officer»), ("Ogre", .«ogre»), ("Ooze", .«ooze»),
  ("Orb", .«orb»), ("Orc", .«orc»), ("Orgg", .«orgg»), ("Orion", .«orion»), ("Otter", .«otter»),
  ("Ouphe", .«ouphe»), ("Ox", .«ox»), ("Oyster", .«oyster»), ("Pangolin", .«pangolin»),
  ("Peasant", .«peasant»), ("Pegasus", .«pegasus»), ("Pentavite", .«pentavite»),
  ("Performer", .«performer»), ("Pest", .«pest»), ("Phelddagrif", .«phelddagrif»),
  ("Phoenix", .«phoenix»), ("Phyrexian", .«phyrexian»), ("Pilot", .«pilot»),
  ("Pincher", .«pincher»), ("Pirate", .«pirate»), ("Plant", .«plant»), ("Platypus", .«platypus»),
  ("Porcupine", .«porcupine»), ("Possum", .«possum»), ("Praetor", .«praetor»),
  ("Primarch", .«primarch»), ("Prism", .«prism»), ("Processor", .«processor»), ("Q", .«q»),
  ("Qu", .«qu»), ("Rabbit", .«rabbit»), ("Raccoon", .«raccoon»), ("Ranger", .«ranger»),
  ("Rat", .«rat»), ("Rebel", .«rebel»), ("Reflection", .«reflection»), ("Rhino", .«rhino»),
  ("Rigger", .«rigger»), ("Robot", .«robot»), ("Rogue", .«rogue»), ("Romulan", .«romulan»),
  ("Sable", .«sable»), ("Salamander", .«salamander»), ("Samurai", .«samurai»), ("Sand", .«sand»),
  ("Saproling", .«saproling»), ("Satyr", .«satyr»), ("Scarecrow", .«scarecrow»),
  ("Scientist", .«scientist»), ("Scion", .«scion»), ("Scorpion", .«scorpion»),
  ("Scout", .«scout»), ("Sculpture", .«sculpture»), ("Seal", .«seal»), ("Serf", .«serf»),
  ("Serpent", .«serpent»), ("Servo", .«servo»), ("Shade", .«shade»), ("Shaman", .«shaman»),
  ("Shapeshifter", .«shapeshifter»), ("Shark", .«shark»), ("Sheep", .«sheep»),
  ("Shi'ar", .«shiar»), ("Siren", .«siren»), ("Skeleton", .«skeleton»), ("Skrull", .«skrull»),
  ("Skunk", .«skunk»), ("Slith", .«slith»), ("Sliver", .«sliver»), ("Sloth", .«sloth»),
  ("Slug", .«slug»), ("Snail", .«snail»), ("Snake", .«snake»), ("Soldier", .«soldier»),
  ("Soltari", .«soltari»), ("Sorcerer", .«sorcerer»), ("Spawn", .«spawn»),
  ("Specter", .«specter»), ("Spellshaper", .«spellshaper»), ("Sphinx", .«sphinx»),
  ("Spider", .«spider»), ("Spike", .«spike»), ("Spirit", .«spirit»), ("Splinter", .«splinter»),
  ("Sponge", .«sponge»), ("Spy", .«spy»), ("Squid", .«squid»), ("Squirrel", .«squirrel»),
  ("Starfish", .«starfish»), ("Surrakar", .«surrakar»), ("Survivor", .«survivor»),
  ("Symbiote", .«symbiote»), ("Synth", .«synth»), ("Talaxian", .«talaxian»),
  ("Talosian", .«talosian»), ("Tamarian", .«tamarian»), ("Tellarite", .«tellarite»),
  ("Tentacle", .«tentacle»), ("Tetravite", .«tetravite»), ("Thalakos", .«thalakos»),
  ("Tholian", .«tholian»), ("Thopter", .«thopter»), ("Thrull", .«thrull»),
  ("Tiefling", .«tiefling»), ("Time Lord", .«timeLord»), ("Tosk", .«tosk»), ("Toy", .«toy»),
  ("Treefolk", .«treefolk»), ("Tribble", .«tribble»), ("Trill", .«trill»),
  ("Trilobite", .«trilobite»), ("Triskelavite", .«triskelavite»), ("Troll", .«troll»),
  ("Turtle", .«turtle»), ("Tyranid", .«tyranid»), ("Unicorn", .«unicorn»), ("Utrom", .«utrom»),
  ("Vampire", .«vampire»), ("Varmint", .«varmint»), ("Vau-N'Akat", .«vauNAkat»),
  ("Vedalken", .«vedalken»), ("Villain", .«villain»), ("Volver", .«volver»), ("Vorta", .«vorta»),
  ("Vulcan", .«vulcan»), ("Wall", .«wall»), ("Walrus", .«walrus»), ("Warlock", .«warlock»),
  ("Warrior", .«warrior»), ("Weasel", .«weasel»), ("Weird", .«weird»), ("Werewolf", .«werewolf»),
  ("Whale", .«whale»), ("Wizard", .«wizard»), ("Wolf", .«wolf»), ("Wolverine", .«wolverine»),
  ("Wombat", .«wombat»), ("Worm", .«worm»), ("Wraith", .«wraith»), ("Wurm", .«wurm»),
  ("Xindi", .«xindi»), ("Yeti", .«yeti»), ("Zombie", .«zombie»), ("Zubera", .«zubera»)]

end MTG
